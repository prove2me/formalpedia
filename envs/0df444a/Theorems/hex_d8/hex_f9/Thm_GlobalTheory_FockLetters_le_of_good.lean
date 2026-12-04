-- Prove2me | Theorems.hex_d8.hex_f9.Thm_GlobalTheory_FockLetters_le_of_good
-- name    : GlobalTheory.FockLetters.le_of_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:25.729086+00:00
-- url     : https://prove2.me/theorems/d8f98378-d82a-51dd-a3dd-3f4a21097806
-- title:
--   Fock Letters: le of good
-- statement:
--   The Fock Letters construction uses the le of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLettersHarmMemHHa.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLettersHarmMemHHa.lean#L32-L37

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_49.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TauPsiApply
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockDeltaBasePolynomialStatement
import Definitions.hex_48.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockActionBasePolynomialStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FockLetters
variable {D : D7} {H : Geo.Tor.Host D.host.E}
variable (Dw : Datum H) {m n : ℕ} (hΨ : ∀ τ : D.host.E →+* ℂ, InPsi H τ ↔ ∃ ρ, τ = tauE D ρ) (hm : m = Dw.p + Dw.q)
include hΨ

theorem GlobalTheory.FockLetters.le_of_good {w : Weight D n} {a : (D.host.E →+* ℂ) × ℕ → ℕ} (hw : w.Good) (hwt : WtIs Dw w a) :
    Dw.p + Dw.q ≤ n := by sorry
