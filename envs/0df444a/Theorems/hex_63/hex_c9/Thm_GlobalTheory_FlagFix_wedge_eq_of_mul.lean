-- Prove2me | Theorems.hex_63.hex_c9.Thm_GlobalTheory_FlagFix_wedge_eq_of_mul
-- name    : GlobalTheory.FlagFix.wedge_eq_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:09.685872+00:00
-- url     : https://prove2.me/theorems/63c9c249-729a-5737-b3c4-69b04f3e6df1
-- title:
--   Flag Fix: wedge eq of mul
-- statement:
--   The Flag Fix construction uses the wedge eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FixesWedgeAndForm.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FixesWedgeAndForm.lean#L15-L28

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_91.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompoundMatrixCauchyBinetPropertiesStatement
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.FlagFix
open Formalism.QuantumDeterminants

theorem GlobalTheory.FlagFix.wedge_eq_of_mul {n l : ℕ} (f f' : Fin l → Fin n → ℂ) (U : Matrix (Fin l) (Fin l) ℂ)
    (hU0 : ∀ c a, a < c → U c a = 0) (hU1 : ∀ c, U c c = 1)
    (h : ∀ i a, f' a i = ∑ c, f c i * U c a) : wedge f' = wedge f := by sorry
