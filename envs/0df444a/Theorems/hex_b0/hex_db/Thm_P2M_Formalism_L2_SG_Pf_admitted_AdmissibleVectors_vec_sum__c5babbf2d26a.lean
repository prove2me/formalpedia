-- Prove2me | Theorems.hex_b0.hex_db.Thm_P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_sum__c5babbf2d26a
-- name    : P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_sum__c5babbf2d26a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:19.824315+00:00
-- url     : https://prove2.me/theorems/b0db5e8e-7c97-5c4f-9233-05ce2a32fdd9
-- title:
--   P2 M Formalism L2 SG Pf admitted Admissible Vectors vec sum  c5babbf2d26a: P2 M Formalism L2 SG Pf admitted Admissible Vectors vec sum  c5babbf2d26a
-- statement:
--   The P2 M Formalism L2 SG Pf admitted Admissible Vectors vec sum  c5babbf2d26a construction uses the P2 M Formalism L2 SG Pf admitted Admissible Vectors vec sum  c5babbf2d26a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/HasDerivAtDS.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/HasDerivAtDS.lean#L93-L100

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.L2.SG.Pf.admitted.AdmissibleVectors
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_sum__c5babbf2d26a (hσ : IsURepOn (UJset ε) σ) (w : H) {ι : Type} (s : Finset ι)
    (Φ : ι → Matrix (Fin n) (Fin n) ℂ → ℂ) (hΦ : ∀ i, IsTest (Φ i)) :
    Formalism.MainNotions.BridgeCPX.vec ε σ w (∑ i ∈ s, Φ i) = ∑ i ∈ s, Formalism.MainNotions.BridgeCPX.vec ε σ w (Φ i) := by sorry

alias «Formalism».«L2».«SG».«Pf».«admitted».«AdmissibleVectors».«vec_sum'» := P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_sum__c5babbf2d26a
