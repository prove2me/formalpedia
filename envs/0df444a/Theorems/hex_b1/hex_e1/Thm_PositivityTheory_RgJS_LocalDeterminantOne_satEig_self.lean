-- Prove2me | Theorems.hex_b1.hex_e1.Thm_PositivityTheory_RgJS_LocalDeterminantOne_satEig_self
-- name    : PositivityTheory.RgJS.LocalDeterminantOne.satEig_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:46.961307+00:00
-- url     : https://prove2.me/theorems/b1e1796a-aefa-5e9b-b9c6-8e03c5125047
-- title:
--   Local Determinant One: sat Eig self
-- statement:
--   The Local Determinant One construction uses the sat Eig self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantOneCharacters/DeterminantOneConditionHolds.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantOneCharacters/DeterminantOneConditionHolds.lean#L32-L38

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_7f.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalVectorMemFixedRight
import Definitions.hex_7f.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantOneCharacters_DeterminantOneConditionHolds
import Theorems.hex_f5.hex_d7.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Meas_card
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalDeterminantOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.LocalDeterminantOne.satEig_self (q a : ℕ) (B : Multiset ℂˣ) (hB : B.card = a) :
    GlobalTheory.LFun.satEig q a B a = ((B.prod : ℂˣ) : ℂ) := by sorry
