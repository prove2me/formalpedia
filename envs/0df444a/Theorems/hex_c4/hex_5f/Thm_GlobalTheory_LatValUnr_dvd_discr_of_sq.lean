-- Prove2me | Theorems.hex_c4.hex_5f.Thm_GlobalTheory_LatValUnr_dvd_discr_of_sq
-- name    : GlobalTheory.LatValUnr.dvd_discr_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:38:55.483526+00:00
-- url     : https://prove2.me/theorems/c45fffb9-e456-5ed2-b1f8-34bdea863596
-- title:
--   Lat Val Unr: dvd discr of sq
-- statement:
--   The Lat Val Unr construction uses the dvd discr of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L86-L107

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr

theorem GlobalTheory.LatValUnr.dvd_discr_of_sq {E : Type} [Field E] [NumberField E] {d : ℕ} (hd : d.Prime) {w : E} (hw : w ^ 2 = -(d : E)) :
    (d : ℤ) ∣ discr E := by sorry
