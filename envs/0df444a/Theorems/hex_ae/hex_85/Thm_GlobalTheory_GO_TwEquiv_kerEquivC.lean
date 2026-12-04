-- Prove2me | Theorems.hex_ae.hex_85.Thm_GlobalTheory_GO_TwEquiv_kerEquivC
-- name    : GlobalTheory.GO.TwEquiv.kerEquivC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:44:49.249737+00:00
-- url     : https://prove2.me/theorems/ae850dc6-78ed-529e-9951-34cd26dcbd7e
-- title:
--   Tw Equiv: ker Equiv C
-- statement:
--   The Tw Equiv construction uses the ker Equiv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistedStartColumnReading.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistedStartColumnReading.lean#L121-L123

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CardStabDvdAutU
import Definitions.hex_59.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormMapOfFinOrder
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
  (P : LevFam X.E X.K R.r Pr.vGs) (c : TopDepth R cst.M)
variable {W Ch sel mu cst L A u m2 b hY P c}

theorem GlobalTheory.GO.TwEquiv.kerEquivC (h : TwEquiv W Ch sel mu cst L A u m2 b hY P c) (hX : X.Ok) (hPr : Pr.Ok) (hm : R.m = m2 + 2) (hc : cst.Ok)
    (H : TilOk Pr sel mu u) : KerEquivC W Ch sel mu cst L A u m2 b hY P := by sorry
