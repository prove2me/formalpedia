-- Prove2me | Theorems.hex_c1.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Perturb_proof_74b891397588
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Perturb_proof_74b891397588
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:39.091161+00:00
-- url     : https://prove2.me/theorems/c1d3b52d-9572-5c85-a21f-85aa02003a70
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Perturb proof 74b891397588: P2 M Ground Theory Heights  Heights Hilbert Samuel Perturb proof 74b891397588
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Perturb proof 74b891397588 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Perturb proof 74b891397588 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L27-L42

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Perturb_proof_74b891397588 (hGen : SmallGenTwist.Statement) (hSemi : SemiposTwist.Statement)
    (hDeg : GenDegTwist.Statement) (hFib : GenOnFibres.Statement) (hAmp : AmpleOfGenTwist.Statement) :
    Perturb.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Perturb».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Perturb_proof_74b891397588
