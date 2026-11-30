-- Prove2me | Theorems.hex_9d.hex_63.Thm_OAI_Saxl_signTwist_irreducible
-- name    : OAI.Saxl.signTwist_irreducible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:22:26.490121+00:00
-- url     : https://prove2.me/theorems/9d63bfc7-a2e5-4d0e-b570-7441e448802f
-- title:
--   Twisting an irreducible representation of $S_n$ by the sign character preserves irreducibility
-- statement:
--   Let $n\in\mathbb{N}$, let $S_n$ be the symmetric group on $\{0,1,\dots,n-1\}$ with sign character $\operatorname{sgn}:S_n\to\{\pm1\}$, and let $\rho$ be a representation of $S_n$ on a complex vector space $V$ (of any dimension). The *sign twist* of $\rho$ is the representation on the same space
--   $$
--   (\operatorname{sgn}\otimes\rho)(g)=\operatorname{sgn}(g)\,\rho(g)\qquad(g\in S_n).
--   $$
--   If $\rho$ is irreducible, that is, $V$ has exactly two $\rho$-invariant linear subspaces, namely $0$ and $V\neq0$, then $\operatorname{sgn}\otimes\rho$ is irreducible as well.
--
--   Together with the irreducibility of Specht modules, this is what allows Schur's lemma to be applied to intertwiners into a sign-twisted Specht module, as in the isomorphism between a Specht module and the sign twist of the Specht module of the transposed shape.
--
--   **Formalization Note** Irreducibility is Mathlib's `Representation.IsIrreducible`, i.e. `IsSimpleOrder` on the lattice of subrepresentations, which includes the requirement $V\neq0$. The sign twist is `signTwist ρ`, defined by `signC g • ρ g` with `signC` the sign as a complex number.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/SignEquivalence.lean#L28-L47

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
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence

open OAI OAI.Saxl
open scoped TensorProduct
universe uV

theorem OAI.Saxl.signTwist_irreducible {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (signTwist ρ) := by sorry
