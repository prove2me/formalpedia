-- Prove2me | Theorems.hex_d2.hex_0a.Thm_P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1
-- name    : P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:57.537525+00:00
-- url     : https://prove2.me/theorems/d20a21e3-a725-5d41-a302-65d84c5eea71
-- title:
--   P2 M Positivity Theory Rg Rs Induced Tensor Map D unip add  2fb7f7fd06a1: P2 M Positivity Theory Rg Rs Induced Tensor Map D unip add  2fb7f7fd06a1
-- statement:
--   The P2 M Positivity Theory Rg Rs Induced Tensor Map D unip add  2fb7f7fd06a1 construction uses the P2 M Positivity Theory Rg Rs Induced Tensor Map D unip add  2fb7f7fd06a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapD.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapD.lean#L69-L71

import Definitions.hex_76.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapC
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_93.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1 {R : Type} [CommRing R] {a r : ℕ} (x y : BlockIx a r → R) : unip (x + y) = unip x * unip y := by sorry

alias «PositivityTheory».«Rg».«Rs».«InducedTensorMap».«D».«unip_add'» := P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1
