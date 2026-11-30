-- Prove2me | Theorems.hex_98.hex_8b.Thm_GlobalTheory_UCls_IdxK_smul_mem_hat
-- name    : GlobalTheory.UCls.IdxK.smul_mem_hat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:37.278919+00:00
-- url     : https://prove2.me/theorems/988bc3f0-cc05-4b18-a696-04210764d8e3
-- title:
--   Idx K: smul mem hat
-- statement:
--   The Idx K construction uses the smul mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L26-L39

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

theorem GlobalTheory.UCls.IdxK.smul_mem_hat {n : ℕ} {L : Set (Fin n → E)} (hL : ∀ o : 𝓞 E, ∀ x ∈ L, o • x ∈ L)
    {a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F}
    (ha : ∀ v, a v ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v) (o : 𝓞 E)
    {z : Fin n → RA F E} (hz : z ∈ hat F L) : (a ⊗ₜ[F] (o : E)) • z ∈ hat F L := by sorry
