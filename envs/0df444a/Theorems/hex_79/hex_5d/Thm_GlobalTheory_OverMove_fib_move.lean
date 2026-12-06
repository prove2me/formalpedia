-- Prove2me | Theorems.hex_79.hex_5d.Thm_GlobalTheory_OverMove_fib_move
-- name    : GlobalTheory.OverMove.fib_move
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:10:33.209125+00:00
-- url     : https://prove2.me/theorems/795de75a-17a8-5248-bb66-8ff1ad15d11f
-- title:
--   Over Move: fib move
-- statement:
--   The Over Move construction uses the fib move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L184-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L184-L206

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S₂ T : Scheme.{0}}
variable {D : Datum H} {l l₂ : Level H} {Xo : Moduli D l} {Xo₂ : Moduli D l₂}

theorem GlobalTheory.OverMove.fib_move (hL : Laws) (hd : l.Dvd l₂) {k : Type} [Field k] {s : Sp k ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s}
    {x x' : Sp k ⟶ Xo₂.X} {n : SABMap o.t Xo₂.univ.t x} {n' : SABMap o.t Xo₂.univ.t x'} (hn : Fib o n) (hn' : Fib o n')
    {r : Xo₂.X ⟶ Xo.X} {m : SABMap Xo₂.univ.t Xo.univ.t r} (hm : Lev m) {g : Sim D} (hg : g.InGam l l₂)
    {ρ : Xo₂.X ⟶ Xo₂.X} (ν : SABMap Xo₂.univ.t Xo₂.univ.t ρ)
    (hν : ∀ a, (Xo₂.univ.eta (g.f l₂.M a)).left ≫ ν.φ = ρ ≫ (Xo₂.univ.eta a).left)
    (hx : x' = x ≫ ρ) : n'.φ = n.φ ≫ ν.φ := by sorry
