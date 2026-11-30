-- Prove2me | Theorems.hex_4f.hex_6b.Thm_GlobalTheory_UCls_IdxK_isKM_inv_mul
-- name    : GlobalTheory.UCls.IdxK.isKM_inv_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:49:15.01779+00:00
-- url     : https://prove2.me/theorems/4f6bd501-e8c3-42d6-a2b2-a7a998704f5f
-- title:
--   Idx K: is KM inv mul
-- statement:
--   The Idx K construction uses the is KM inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L90-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L90-L120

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

theorem GlobalTheory.UCls.IdxK.isKM_inv_mul {n M : ℕ} {c : E ≃ₐ[F] E} {G : Matrix (Fin n) (Fin n) E} {L : Set (Fin n → E)}
    {g s : Matrix (Fin n) (Fin n) (RA F E)} (hg : IsKM c G L 1 g) (hs : IsKM c G L 1 s) (hsd : s.det = 1)
    (hgs : ∀ x ∈ hat F L, ∃ y ∈ hat F L, g *ᵥ x - s *ᵥ x = M • y) : IsKM c G L M (s⁻¹ * g) := by sorry
