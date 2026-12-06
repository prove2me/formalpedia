-- Prove2me | Theorems.hex_9d.hex_9d.Thm_GlobalTheory_OmegaGlobal_toOmega_bijective
-- name    : GlobalTheory.OmegaGlobal.toOmega_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:09.655496+00:00
-- url     : https://prove2.me/theorems/9d9dfef6-c661-53ec-9c9f-8a68cec02f64
-- title:
--   Omega Global: to Omega bijective
-- statement:
--   The Omega Global construction uses the to Omega bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoToBidualOfLocalFrames.lean#L96-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoToBidualOfLocalFrames.lean#L96-L137

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.LieVB
open GlobalTheory.VB
open GlobalTheory.Twist (resM resM_self app_resM)
open GlobalTheory.QCoh (appLinear freeModule)
open GlobalTheory GlobalTheory.OmegaGlobal
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G]

theorem GlobalTheory.OmegaGlobal.toOmega_bijective (O : Type) [CommRing O] (G : Over (Sp O)) [GrpObj G]
    [QuasiSeparated G.hom] [Smooth G.hom]
    (ht : Function.Bijective (tangent : LieG G → Γ(Lie G, ⊤))) :
    Function.Bijective (toOmega G) := by sorry
