-- Prove2me | Theorems.hex_d1.hex_1a.Thm_GlobalTheory_TorRef_polDescSt_of_polMapSt
-- name    : GlobalTheory.TorRef.polDescSt_of_polMapSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:45:32.164391+00:00
-- url     : https://prove2.me/theorems/d11ad2c4-0d07-5ab3-9765-3b70b42e35ce
-- title:
--   Tor Ref: pol Desc St of pol Map St
-- statement:
--   The Tor Ref construction uses the pol Desc St of pol Map St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialDescentOfMap.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialDescentOfMap.lean#L14-L17

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbeddingStatement
import Definitions.hex_bc.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenEmbeddingOfLevelOneStatement
import Definitions.hex_96.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.polDescSt_of_polMapSt : PolMapSt → PolDescSt := by sorry
