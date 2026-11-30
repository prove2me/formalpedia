-- Prove2me | Theorems.hex_6f.hex_59.Thm_GlobalTheory_St_G_GlobIdx_prod_relIndex_dvd
-- name    : GlobalTheory.St.G.GlobIdx.prod_relIndex_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:02.359309+00:00
-- url     : https://prove2.me/theorems/6f598c43-1500-5d3f-aa42-29fe469ccb05
-- title:
--   Glob Idx: prod rel Index dvd
-- statement:
--   The Glob Idx construction uses the prod rel Index dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLocalRelIndexDvdHermitianDual.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLocalRelIndexDvdHermitianDual.lean#L11-L44

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlaces
import Definitions.hex_61.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalRelIndexDvdHermitianDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.GlobIdx

theorem GlobalTheory.St.G.GlobIdx.prod_relIndex_dvd {G ι : Type} [AddCommGroup G] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    (B A : AddSubgroup G) (H K : ∀ i, AddSubgroup (M i)) (φ : ∀ i, G →+ M i) (S : Finset ι)
    (hA : ∀ i, ∀ x ∈ A, φ i x ∈ K i) (hB : ∀ i, ∀ x ∈ B, φ i x ∈ H i)
    (hs : ∀ y : ∀ i, M i, (∀ i, y i ∈ K i) → ∃ x ∈ A, ∀ i ∈ S, φ i x - y i ∈ H i) :
    ∏ i ∈ S, (H i).relIndex (K i) ∣ B.relIndex A := by sorry
