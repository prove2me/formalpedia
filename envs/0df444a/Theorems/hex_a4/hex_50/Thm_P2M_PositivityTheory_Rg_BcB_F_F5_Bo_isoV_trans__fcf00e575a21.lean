-- Prove2me | Theorems.hex_a4.hex_50.Thm_P2M_PositivityTheory_Rg_BcB_F_F5_Bo_isoV_trans__fcf00e575a21
-- name    : P2M_PositivityTheory_Rg_BcB_F_F5_Bo_isoV_trans__fcf00e575a21
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:28:34.995171+00:00
-- url     : https://prove2.me/theorems/a450388e-64f7-59f4-9ea7-2256d716d51b
-- title:
--   P2 M Positivity Theory Rg Bc B F F5 Bo iso V trans  fcf00e575a21: P2 M Positivity Theory Rg Bc B F F5 Bo iso V trans  fcf00e575a21
-- statement:
--   The P2 M Positivity Theory Rg Bc B F F5 Bo iso V trans  fcf00e575a21 construction uses the P2 M Positivity Theory Rg Bc B F F5 Bo iso V trans  fcf00e575a21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/FixedMonoBo.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/FixedMonoBo.lean#L25-L28

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParabolicDoubleCosetsOrbitalIntegral
import Definitions.hex_da.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FixedMonoBo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_F_F5_Bo_isoV_trans__fcf00e575a21 {U V V' : Submodule ℂ (Sm E N)} (h : SpectralAccumulation.IsoV U V) (h' : SpectralAccumulation.IsoV V V') : SpectralAccumulation.IsoV U V' := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«F5».«Bo».«isoV_trans'» := P2M_PositivityTheory_Rg_BcB_F_F5_Bo_isoV_trans__fcf00e575a21
