-- Prove2me | Theorems.hex_8a.hex_6d.Thm_UpperTheory_Gal_Seam_isCrys_of_isAdmP
-- name    : UpperTheory.Gal.Seam.isCrys_of_isAdmP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:41.283726+00:00
-- url     : https://prove2.me/theorems/8a6d9c48-327c-59a0-81f8-6358bd53c6b1
-- title:
--   Seam: is Crys of is Adm P
-- statement:
--   The Seam construction uses the is Crys of is Adm P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/AdmCrys.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/AdmCrys.lean#L109-L113

import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
import Definitions.hex_8c.hex_50.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JointApproxOfMem
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_25.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorProductBasisCoordinates
import Definitions.hex_06.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInvariantsEqOfInvertiblePeriodMatrix
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_b6.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_AdmCrys
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem UpperTheory.Gal.Seam.isCrys_of_isAdmP :
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K L : FinExt l) (d : ℕ) (r : ↥(GK K) →* GL (Fin d) ℚ_[l]) (r' : ↥(GK K) →* GL (Fin d) ↥L.1), (∀ σ i j, (r' σ).val i j = algebraMap ℚ_[l] ↥L.1 ((r σ).val i j)) → UpperTheory.Gal.Seam.IsAdmP P (GK K) (fun σ => (r σ : Matrix (Fin d) (Fin d) ℚ_[l])) → Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) (GlobalTheory.CongPhi.matRep L r') := by sorry
