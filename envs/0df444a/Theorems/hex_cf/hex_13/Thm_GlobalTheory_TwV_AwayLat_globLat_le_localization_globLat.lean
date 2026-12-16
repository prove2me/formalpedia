-- Prove2me | Theorems.hex_cf.hex_13.Thm_GlobalTheory_TwV_AwayLat_globLat_le_localization_globLat
-- name    : GlobalTheory.TwV.AwayLat.globLat_le_localization_globLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:09:19.480111+00:00
-- url     : https://prove2.me/theorems/cf138600-9583-5a48-94e3-045ec66b08bc
-- title:
--   Away Lat: glob Lat le localization glob Lat
-- statement:
--   The Away Lat construction uses the glob Lat le localization glob Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDecorationAgreeBelow.lean#L267-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointDecorationAgreeBelow.lean#L267-L304

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_3f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTer
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDecorationAgreeBelow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.TwV.AwayLat.globLat_le_localization_globLat (Lb : Submodule (𝓞 E) (Fin n → E)) (hf : Module.Finite (𝓞 E) Lb)
    (hs : Submodule.span E (Lb : Set (Fin n → E)) = ⊤)
    (x x₁ : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Q : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (hQ : v.asIdeal = Q.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)))
    (hx : Formalism.UG.bc (Formalism.UG.prV (E := E) v) x₁ = Formalism.UG.bc (Formalism.UG.prV (E := E) v) x) :
    Formalism.UG.CS.globLat x Lb ≤ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Formalism.UG.CS.globLat x₁ Lb) := by sorry
