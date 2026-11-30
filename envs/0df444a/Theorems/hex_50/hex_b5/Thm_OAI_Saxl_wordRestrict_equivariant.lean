-- Prove2me | Theorems.hex_50.hex_b5.Thm_OAI_Saxl_wordRestrict_equivariant
-- name    : OAI.Saxl.wordRestrict_equivariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:24:30.216776+00:00
-- url     : https://prove2.me/theorems/50b5e11d-90b2-4094-99b2-2ee5e5b063ea
-- title:
--   Restriction-contraction of word tensors to selected positions is equivariant for compatible permutations
-- statement:
--   Write $[m]=\{0,1,\dots,m-1\}$ and let $S_m$ be the symmetric group on $[m]$. For $m,d\in\mathbb{N}$ let $W_{m,d}$ be the space of functions from words $w:[m]\to[d]$ to $\mathbb{C}$, on which $S_m$ acts by $(g\cdot x)(w)=x(w\circ g)$; thus the indicator $\delta_w$ of a word is sent to $\delta_{w\circ g^{-1}}$.
--
--   Let $a,n,d,e\in\mathbb{N}$, let $i:[a]\to[n]$ be an injective map selecting $a$ of the $n$ positions, and let $j:[d]\to[e]$ be an injective map embedding a $d$-letter alphabet into an $e$-letter alphabet. The *restriction-contraction* map $R_{i,j}:W_{n,e}\to W_{a,d}$ is the linear map
--   $$
--   R_{i,j}(x)(\beta)=\sum_{\substack{\gamma:[n]\to[e]\\ \gamma\circ i=j\circ\beta}}x(\gamma)\qquad(\beta:[a]\to[d]),
--   $$
--   which prescribes the letter $j(\beta(k))$ at each selected position $i(k)$ and sums over all letters at the remaining positions.
--
--   Let $g\in S_n$ and $h\in S_a$ be compatible with $i$, in the sense that $g(i(k))=i(h(k))$ for every $k\in[a]$. Then for every $x\in W_{n,e}$,
--   $$
--   R_{i,j}(g\cdot x)=h\cdot R_{i,j}(x).
--   $$
--
--   Summing over the unselected positions amounts to contracting those tensor factors with the all-ones functional. The compatibility condition says that $g$ maps the selected positions among themselves, acting there as $h$, while it may permute the unselected positions arbitrarily. In the Pieri restriction from the Specht module of a Young diagram to that of a subdiagram, $i$ selects the positions of the cells of the subdiagram and $j$ embeds its row indices, and this lemma supplies the equivariance of that restriction map.
--
--   **Formalization Note** $R_{i,j}$ is `wordRestrict i j` with embeddings `i : Fin a ↪ Fin n` and `j : Fin d ↪ Fin e`; the action on word spaces is `wordRep`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/PieriRestriction.lean#L66-L89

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
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction

open OAI OAI.Saxl
open scoped TensorProduct

theorem OAI.Saxl.wordRestrict_equivariant {a n d e : ℕ} (i : Fin a ↪ Fin n) (j : Fin d ↪ Fin e)
    (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a)) (hi : ∀ k, g (i k) = i (h k))
    (x : WordSpace n e) :
    wordRestrict i j (wordRep n e g x) = wordRep a d h (wordRestrict i j x) := by sorry
