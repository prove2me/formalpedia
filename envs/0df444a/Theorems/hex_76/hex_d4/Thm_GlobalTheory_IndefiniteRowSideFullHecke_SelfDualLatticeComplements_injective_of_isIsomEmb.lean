-- Prove2me | Theorems.hex_76.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeComplements_injective_of_isIsomEmb
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.injective_of_isIsomEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:45:10.202303+00:00
-- url     : https://prove2.me/theorems/76d422b4-b408-4294-bcf4-b4275df756bf
-- title:
--   Self Dual Lattice Complements: injective of is Isom Emb
-- statement:
--   The Self Dual Lattice Complements construction uses the injective of is Isom Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SelfDualLatticeComplements.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SelfDualLatticeComplements.lean#L54-L60

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
open NumberField Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.injective_of_isIsomEmb {W' W : HSpace E} {ι : W'.V →ₗ[E] W.V}
    (h : HSpace.IsIsomEmb W' W ι) : Function.Injective ι := by sorry
