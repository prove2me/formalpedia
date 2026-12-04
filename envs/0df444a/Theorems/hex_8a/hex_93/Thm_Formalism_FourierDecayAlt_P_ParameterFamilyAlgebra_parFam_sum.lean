-- Prove2me | Theorems.hex_8a.hex_93.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parFam_sum
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parFam_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:57.213324+00:00
-- url     : https://prove2.me/theorems/8a93d194-1d6d-5f7d-a891-b8a572260db1
-- title:
--   Parameter Family Algebra: par Fam sum
-- statement:
--   The Parameter Family Algebra construction uses the par Fam sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParFamIntegrable.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParFamIntegrable.lean#L33-L42

import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_70.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParFamIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Par : Type} [NormedAddCommGroup Par]
  [NormedSpace ℝ Par] {U₀ : Set (Par × Mt k ρ)}

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parFam_sum {ι : Type} (s : Finset ι) {f : ι → Par × Mt k ρ → E}
    (hf : ∀ i ∈ s, PBI.ParFam k ρ U₀ (f i)) : PBI.ParFam k ρ U₀ (fun q => ∑ i ∈ s, f i q) := by sorry
