-- Prove2me | Theorems.hex_9d.hex_b4.Thm_UpperTheory_Esk_DeterminantRepresentatives_absF_loc
-- name    : UpperTheory.Esk.DeterminantRepresentatives.absF_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T19:24:13.183195+00:00
-- url     : https://prove2.me/theorems/9db4051f-be04-5202-93c0-569c392e2ad5
-- title:
--   Determinant Representatives: abs F loc
-- statement:
--   The Determinant Representatives construction uses the abs F loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/DRepsP.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/DRepsP.lean#L65-L72

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_29.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkReps
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkComm
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_86.hex_10.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_DRepsP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DeterminantRepresentatives
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.DeterminantRepresentatives.absF_loc (w : Pl F) (g : GL (Fin 2) (w.adicCompletion F))
    (hg : Matrix.GeneralLinearGroup.det g = atFin w (unif w)) :
    absF (Matrix.GeneralLinearGroup.det (locGL F 2 w g)) = (normV w : ℝ)⁻¹ := by sorry
