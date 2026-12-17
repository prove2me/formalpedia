-- Prove2me | Theorems.hex_4a.hex_be.Thm_GlobalTheory_ZarhinFam_prod_zpow_smul_one
-- name    : GlobalTheory.ZarhinFam.prod_zpow_smul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:35:05.960935+00:00
-- url     : https://prove2.me/theorems/4abe3ea3-b259-5fc3-8697-47d8ed554ec8
-- title:
--   Zarhin Fam: prod zpow smul one
-- statement:
--   The Zarhin Fam construction uses the prod zpow smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L24-L26

import Mathlib
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.prod_zpow_smul_one {G : Type} [CommGroup G] (c : ℤ) (w : Fin 4 → G) (a : Fin 4) :
    ∏ i, w i ^ (c • (1 : Matrix (Fin 4) (Fin 4) ℤ)) a i = w a ^ c := by sorry
