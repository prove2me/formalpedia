-- Prove2me | Theorems.hex_c7.hex_44.Thm_P2M_GlobalTheory_HeckeEps_gaussTerm_congr__15e28e7b1742
-- name    : P2M_GlobalTheory_HeckeEps_gaussTerm_congr__15e28e7b1742
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:04:21.940297+00:00
-- url     : https://prove2.me/theorems/c7442602-280d-570d-a9e1-6e6c490f960c
-- title:
--   P2 M Global Theory Hecke Eps gauss Term congr  15e28e7b1742: P2 M Global Theory Hecke Eps gauss Term congr  15e28e7b1742
-- statement:
--   The P2 M Global Theory Hecke Eps gauss Term congr  15e28e7b1742 construction uses the P2 M Global Theory Hecke Eps gauss Term congr  15e28e7b1742 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HeckeTateFunctionalEquationCM.lean#L75-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HeckeTateFunctionalEquationCM.lean#L75-L101

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (AF psiV)
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.HeckeEps
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_HeckeEps_gaussTerm_congr__15e28e7b1742 {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ} (hχ : LevelLe χ w a) {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((a + diffExp w : ℕ) : ℤ))) {y y' : E} (hy : w.valuation E y = 1)
    (hy' : w.valuation E y' = 1) (hd : w.valuation E (y - y') ≤ WithZero.exp (-(a : ℤ))) :
    gaussTerm χ w c y = gaussTerm χ w c y' := by sorry

alias «GlobalTheory».«HeckeEps».«gaussTerm_congr'» := P2M_GlobalTheory_HeckeEps_gaussTerm_congr__15e28e7b1742
