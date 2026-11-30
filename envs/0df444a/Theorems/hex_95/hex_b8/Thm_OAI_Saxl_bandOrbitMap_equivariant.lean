-- Prove2me | Theorems.hex_95.hex_b8.Thm_OAI_Saxl_bandOrbitMap_equivariant
-- name    : OAI.Saxl.bandOrbitMap_equivariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:20:05.958096+00:00
-- url     : https://prove2.me/theorems/95b886ab-2b50-4f25-8d71-f71edf9c35af
-- title:
--   Equivariance of the colored band orbit map under the Young subgroup $S_a\times S_b$
-- statement:
--   Let $n,a,b,k\in\mathbb{N}$. Write $[m]=\{0,1,\dots,m-1\}$ and let $S_m$ be the symmetric group on $[m]$. Let $e:[n]\to[a]\sqcup[b]$ be a bijection; it splits the $n$ positions into $a$ *left* positions $e^{-1}([a])$ and $b$ *right* positions $e^{-1}([b])$. For $h\in S_a$ and $q\in S_b$ let $h\oplus q=e^{-1}\circ(h\sqcup q)\circ e\in S_n$ be the permutation that acts as $h$ on the left positions and as $q$ on the right positions.
--
--   Let $X$ and $Y$ be complex vector spaces (of any dimension), let $\rho$ be a representation of $S_n$ on $X$ and $\tau$ a representation of $S_a$ on $Y$, let $c:[b]\to[k]$ be a coloring and let $F:X\to Y$ be linear. The *band orbit map* $\Phi=\Phi_{e,\rho,c,F}$ sends $x\in X$ to the $Y$-valued function on colorings $w:[b]\to[k]$
--   $$
--   \Phi(x)(w)=\sum_{g\in S_b}\bigl[\,c\circ g^{-1}=w\,\bigr]\;F\bigl(\rho(1\oplus g^{-1})\,x\bigr),
--   $$
--   where the bracket is $1$ if the condition holds and $0$ otherwise.
--
--   Assume that $F$ intertwines the action of the left block, $F(\rho(h\oplus1)x)=\tau(h)F(x)$ for all $h\in S_a$ and $x\in X$. Then for all $h\in S_a$, $q\in S_b$, $x\in X$ and every coloring $w:[b]\to[k]$,
--   $$
--   \Phi\bigl(\rho(h\oplus q)\,x\bigr)(w)=\tau(h)\Bigl(\Phi(x)(w\circ q)\Bigr).
--   $$
--   No condition on the coloring $c$ is needed.
--
--   Equivalently, $\Phi$ is a homomorphism of $S_a\times S_b$-representations from $X$ (with $(h,q)$ acting by $\rho(h\oplus q)$) to the space of $Y$-valued functions on colorings, where $(h,q)$ acts by $\psi\mapsto\bigl(w\mapsto\tau(h)\,\psi(w\circ q)\bigr)$: through $\tau$ on the values and by permuting the positions of the colorings. This is the equivariance input for gluing the band orbit map with band intertwiners.
--
--   **Formalization Note** $\Phi$ is `bandOrbitMap e ρ c F`, $h\oplus q$ is `sumPerm e h q`, and colorings are functions `Fin b → Fin k`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/BandOrbit.lean#L87-L119

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit

open OAI OAI.Saxl
open scoped TensorProduct
universe uX uY

theorem OAI.Saxl.bandOrbitMap_equivariant {n a b k : ℕ} {X : Type uX} {Y : Type uY}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : Fin n ≃ Fin a ⊕ Fin b) (ρ : Representation ℂ (Equiv.Perm (Fin n)) X)
    (τ : Representation ℂ (Equiv.Perm (Fin a)) Y)
    (c : Fin b → Fin k) (F : X →ₗ[ℂ] Y)
    (hF : ∀ h : Equiv.Perm (Fin a), ∀ x, F (ρ (sumPerm e h 1) x) = τ h (F x))
    (h : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (x : X) (w : Fin b → Fin k) :
    bandOrbitMap e ρ c F (ρ (sumPerm e h q) x) w =
      τ h (bandOrbitMap e ρ c F x (w ∘ q)) := by sorry
