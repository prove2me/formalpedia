-- Prove2me | Theorems.hex_4a.hex_0f.Thm_GlobalTheory_CayleyTransport_dsig_conj
-- name    : GlobalTheory.CayleyTransport.dsig_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:43.629995+00:00
-- url     : https://prove2.me/theorems/4a0fdf50-2df3-5422-9f33-7fc910053a51
-- title:
--   Cayley Transport: dsig conj
-- statement:
--   The Cayley Transport construction uses the dsig conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothVectorsComplexDerivedActionCayleyTransport.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothVectorsComplexDerivedActionCayleyTransport.lean#L35-L43

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_c0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransport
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
noncomputable section
open GlobalTheory GlobalTheory.CayleyTransport

theorem GlobalTheory.CayleyTransport.dsig_conj {k r : ℕ} (R : Rep k r) {Q : Mx k r} (hQ : IsUnit Q) (X : Mx k r) (v : R.H) :
    PI.PhMeasCore.dsig (fun g => R.σ (Q⁻¹ * g * Q)) X v =
      PI.UpqRep.dsig (k := k) (r := r) R.σ (Q⁻¹ * X * Q) v := by sorry
