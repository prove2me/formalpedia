-- Prove2me | Theorems.hex_8e.hex_1c.Thm_GlobalTheory_ChainPts_SysB_KerRho_toBase_omegaMap
-- name    : GlobalTheory.ChainPts.SysB.KerRho.toBase_omegaMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:01:24.103202+00:00
-- url     : https://prove2.me/theorems/8e1cb654-a67c-5dfd-9e86-023ed4a8a15f
-- title:
--   Ker Rho: to Base omega Map
-- statement:
--   The Ker Rho construction uses the to Base omega Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapHodgeTate.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapHodgeTate.lean#L66-L69

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog hodgeTate)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate bcChar)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.KerRho

theorem GlobalTheory.ChainPts.SysB.KerRho.toBase_omegaMap {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (R : Type) [CommRing R] [Algebra A R]
    {G G' : PDivGroup p A} (f : G ⟶ G') (w : G'.omega) : (G.toBase R).omega (omegaMap G G' f w) =
      omegaMap _ _ (PDivGroup.baseChangeMap R f) ((G'.toBase R).omega w) := by sorry
