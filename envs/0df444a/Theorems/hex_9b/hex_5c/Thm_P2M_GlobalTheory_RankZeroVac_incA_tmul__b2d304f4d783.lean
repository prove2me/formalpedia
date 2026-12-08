-- Prove2me | Theorems.hex_9b.hex_5c.Thm_P2M_GlobalTheory_RankZeroVac_incA_tmul__b2d304f4d783
-- name    : P2M_GlobalTheory_RankZeroVac_incA_tmul__b2d304f4d783
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:56:26.439017+00:00
-- url     : https://prove2.me/theorems/9b5cf309-6ea9-50b9-840b-fc4141899ee6
-- title:
--   P2 M Global Theory Rank Zero Vac inc A tmul  b2d304f4d783: P2 M Global Theory Rank Zero Vac inc A tmul  b2d304f4d783
-- statement:
--   The P2 M Global Theory Rank Zero Vac inc A tmul  b2d304f4d783 construction uses the P2 M Global Theory Rank Zero Vac inc A tmul  b2d304f4d783 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumRestrictionRankZero.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumRestrictionRankZero.lean#L17-L17

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_89.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumRestrictionRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.ChainOnto
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.RankZeroVac
variable {D : D7}

theorem P2M_GlobalTheory_RankZeroVac_incA_tmul__b2d304f4d783 (e : D.host.E) : incA D e = (1 : AF D.host.F) ⊗ₜ[D.host.F] e := by sorry

alias «GlobalTheory».«RankZeroVac».«incA_tmul'» := P2M_GlobalTheory_RankZeroVac_incA_tmul__b2d304f4d783
