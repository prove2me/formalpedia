-- Prove2me | Theorems.hex_c4.hex_4f.Thm_PositivityTheory_Sph_charSt
-- name    : PositivityTheory.Sph.charSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:08:17.808893+00:00
-- url     : https://prove2.me/theorems/c44fa5b8-27f9-5d49-b0fc-74ffb3962bea
-- title:
--   Sph: char St
-- statement:
--   The Sph construction uses the char St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunChar.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunChar.lean#L14-L31

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersAgreeInertUnramified
import Definitions.hex_8d.hex_dc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem PositivityTheory.Sph.charSt : CharSt := by sorry
