-- Prove2me | Theorems.hex_5e.hex_e4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeMass_SelfDualMass_all_lattices
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass.SelfDualMass.all_lattices
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:48.991131+00:00
-- url     : https://prove2.me/theorems/5ee457da-c9fd-5fe3-bff2-865e74b00904
-- title:
--   Self Dual Mass: all lattices
-- statement:
--   The Self Dual Mass construction uses the all lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SelfDualLatticeMass.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SelfDualLatticeMass.lean#L21-L29

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_51.hex_96.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelfDualLatticeMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass
open NumberField Formalism.BasicNotions

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass.SelfDualMass.all_lattices (h : SelfDualMass) (D : D7) :
    letI := D.host.cmStar
    ∀ W : HSpace D.host.E, PosDefAtRealPlaces W →
      ∀ L : Submodule (𝓞 D.host.E) W.V, Submodule.IsLattice D.host.E L →
        Formalism.HermitianLatticesTheory.IsUnimodular W.hT L →
        Formalism.HermitianLatticesTheory.mass W.hT L = Formalism.MainNotions.StandardLattice.massI D W.rank := by sorry
