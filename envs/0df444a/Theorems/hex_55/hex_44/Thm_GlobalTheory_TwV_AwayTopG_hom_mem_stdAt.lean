-- Prove2me | Theorems.hex_55.hex_44.Thm_GlobalTheory_TwV_AwayTopG_hom_mem_stdAt
-- name    : GlobalTheory.TwV.AwayTopG.hom_mem_stdAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:08.46658+00:00
-- url     : https://prove2.me/theorems/5544c684-b52b-5a33-9f27-82b8f5faf4ac
-- title:
--   Away Top G: hom mem std At
-- statement:
--   The Away Top G construction uses the hom mem std At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTypePrimeInvariantFramesCongruentOn.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTypePrimeInvariantFramesCongruentOn.lean#L20-L24

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_af.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTypePrimeInvariantFramesCongruentOn
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayTopG
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.TopLaw
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TwV.AwayTopG.hom_mem_stdAt {n m : ℕ} (f : HomE E n m) (hf : ∀ j l, IntAt P (f (Pi.single j 1) l)) {v : Sp E n}
    (hv : v ∈ stdAt E n P) : f v ∈ stdAt E m P := by sorry
