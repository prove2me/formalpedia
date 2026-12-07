-- Prove2me | Theorems.hex_cb.hex_f1.Thm_UpperTheory_Gal_Seam_isAdmP_of_isAdm
-- name    : UpperTheory.Gal.Seam.isAdmP_of_isAdm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:10.420723+00:00
-- url     : https://prove2.me/theorems/cbf1a139-8226-56ab-a07c-96dad2552014
-- title:
--   Seam: is Adm P of is Adm
-- statement:
--   The Seam construction uses the is Adm P of is Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/CrystallinePeriodsOfSmooth.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/CrystallinePeriodsOfSmooth.lean#L37-L47

import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism Formalism.BasicNotions DeRhamPotentiallySemistable.DRPst CrystallineSemistableComparison
open scoped Formalism.Per
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}

theorem UpperTheory.Gal.Seam.isAdmP_of_isAdm (T : LocTied6 l P AI) {d : ℕ} {G : Subgroup (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l)}
    {r : G → Matrix (Fin d) (Fin d) ℚ_[l]} (h : IsAdm (Bcr l) G r) : IsAdmP P G r := by sorry
