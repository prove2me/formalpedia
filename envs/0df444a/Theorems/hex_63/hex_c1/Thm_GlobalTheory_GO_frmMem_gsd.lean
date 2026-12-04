-- Prove2me | Theorems.hex_63.hex_c1.Thm_GlobalTheory_GO_frmMem_gsd
-- name    : GlobalTheory.GO.frmMem_gsd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:17.75813+00:00
-- url     : https://prove2.me/theorems/63c175f6-53ff-549d-9c3b-4860a2d057d4
-- title:
--   GO: frm Mem gsd
-- statement:
--   The GO construction uses the frm Mem gsd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CardStabDvdAutU.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CardStabDvdAutU.lean#L71-L71

import Mathlib
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CardStabDvdAutU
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
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (u : Pr.Word) (m2 : ℕ) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
  (Λ : LevFam X.E X.K (R.N R.m) Pr.vGs) (Θ : LevQFam X.E X.K (R.N R.m) (QE sel (mu : Chr X.F X.E X.K)))

theorem GlobalTheory.GO.frmMem_gsd : (frmMem W sel mu L u Λ Θ).gsd = frmGSD (colValF W sel mu u R.m) Λ Θ := by sorry
