-- Prove2me | Theorems.hex_9b.hex_71.Thm_GlobalTheory_UCls_IdxK_cong_of_gens
-- name    : GlobalTheory.UCls.IdxK.cong_of_gens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:14.946683+00:00
-- url     : https://prove2.me/theorems/9b71e694-7c2d-4153-beb7-5fab182b2a35
-- title:
--   Idx K: cong of gens
-- statement:
--   The Idx K construction uses the cong of gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L47-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L47-L88

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensModNsmulOfFgNumberFieldStatement
import Definitions.hex_39.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLeStatement
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.IdxK
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.UCls.IdxK.cong_of_gens {n M : ℕ} {L : Set (Fin n → E)} (hL : ∀ o : 𝓞 E, ∀ x ∈ L, o • x ∈ L)
    (e : Fin n → Fin n → E)
    (he : ∀ x ∈ L, ∃ o : Fin n → 𝓞 E, ∃ y ∈ L, x = ∑ i, o i • e i + M • y)
    (g s : Matrix (Fin n) (Fin n) (RA F E))
    (hg : ∀ x ∈ hat F L, g *ᵥ x ∈ hat F L) (hs : ∀ x ∈ hat F L, s *ᵥ x ∈ hat F L)
    (hgs : ∀ i, ∃ y ∈ hat F L, g *ᵥ fv F (e i) - s *ᵥ fv F (e i) = M • y) :
    ∀ x ∈ hat F L, ∃ y ∈ hat F L, g *ᵥ x - s *ᵥ x = M • y := by sorry
