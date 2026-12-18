-- Prove2me | Theorems.hex_52.hex_bd.Thm_GlobalTheory_CompanionTheory_MatchWord_conv_assoc
-- name    : GlobalTheory.CompanionTheory.MatchWord.conv_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:48:36.070804+00:00
-- url     : https://prove2.me/theorems/52bd0765-b108-5555-9ff8-4ef3f78fb2fc
-- title:
--   Match Word: conv assoc
-- statement:
--   The Match Word construction uses the conv assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingWordOf.lean#L29-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingWordOf.lean#L29-L65

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_70.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingUnitOf
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Definitions.hex_b0.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSplitOf
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_85.Thm_Formalism_UG_P_conv_assoc
import Theorems.hex_d5.hex_2d.Thm_GlobalTheory_BadShare_Basic_conv_assoc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_Orb_conv_assoc
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcB.F.MLM (wordL wordU)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchWord
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem GlobalTheory.CompanionTheory.MatchWord.conv_assoc {K : Subgroup H} (hK : IsCompact (K : Set H)) (hO : IsOpen (K : Set H)) {f g k : H → ℂ}
    (hf : IsHecke K f) (hg : IsHecke K g) (hk : IsHecke K k) (y : H) :
    hint K (fun z => hint K (fun x => f x * g (x⁻¹ * z)) * k (z⁻¹ * y)) =
      hint K (fun x => f x * hint K (fun z => g z * k (z⁻¹ * (x⁻¹ * y)))) := by sorry
