-- Prove2me | Theorems.hex_83.hex_68.Thm_GlobalTheory_FlipCharFormula_finPart_incA
-- name    : GlobalTheory.FlipCharFormula.finPart_incA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:41:41.38706+00:00
-- url     : https://prove2.me/theorems/8368a302-7975-5c93-a3c3-b57f0c0056c2
-- title:
--   Flip Char Formula: fin Part inc A
-- statement:
--   The Flip Char Formula construction uses the fin Part inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharInvCentralFlipIdeleEqProdLocalComponents.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharInvCentralFlipIdeleEqProdLocalComponents.lean#L41-L41

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharInvCentralFlipIdeleEqProdLocalComponents
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_LatVac_finPart_incA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
open GlobalTheory GlobalTheory.FlipCharFormula
variable {D : D7}

theorem GlobalTheory.FlipCharFormula.finPart_incA (k : D.host.E) : finPart D (incA D k) = 1 ⊗ₜ k := by sorry
