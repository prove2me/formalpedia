-- Prove2me | Theorems.hex_bb.hex_4d.Thm_P2M_GlobalTheory_CharsFromWeil_isSplitIdem_conj__e2dfbfe5fe9c
-- name    : P2M_GlobalTheory_CharsFromWeil_isSplitIdem_conj__e2dfbfe5fe9c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:56:58.692029+00:00
-- url     : https://prove2.me/theorems/bb4d42bf-a8c0-52b8-8043-017d1eb019e7
-- title:
--   P2 M Global Theory Chars From Weil is Split Idem conj  e2dfbfe5fe9c: P2 M Global Theory Chars From Weil is Split Idem conj  e2dfbfe5fe9c
-- statement:
--   The P2 M Global Theory Chars From Weil is Split Idem conj  e2dfbfe5fe9c construction uses the P2 M Global Theory Chars From Weil is Split Idem conj  e2dfbfe5fe9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepresentationDeterminesCharUnramifiedSplitP.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepresentationDeterminesCharUnramifiedSplitP.lean#L75-L78

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_75.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsGADet
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationDeterminesCharUnramifiedSplitP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CharsFromWeil
variable {D : D7}

theorem P2M_GlobalTheory_CharsFromWeil_isSplitIdem_conj__e2dfbfe5fe9c {e : AE D} (h : IsSplitIdem D e) : IsSplitIdem D (cA D e) := by sorry

alias «GlobalTheory».«CharsFromWeil».«isSplitIdem_conj'» := P2M_GlobalTheory_CharsFromWeil_isSplitIdem_conj__e2dfbfe5fe9c
