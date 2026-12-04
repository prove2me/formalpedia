-- Prove2me | Theorems.hex_d9.hex_95.Thm_UpperTheory_One_M_mapsToProd_tw
-- name    : UpperTheory.One.M.mapsToProd_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:59.314845+00:00
-- url     : https://prove2.me/theorems/d995206c-1e58-5174-bcf0-a071ad16aef8
-- title:
--   M: maps To Prod tw
-- statement:
--   The M construction uses the maps To Prod tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SupportCompat.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SupportCompat.lean#L11-L33

import Definitions.hex_c4.hex_b1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_IsIrreducibleOfIsIrrRep
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible
import Definitions.hex_04.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SupportCompat
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open UpperTheory UpperTheory.One UpperTheory.One.M
open GlobalTheory GlobalTheory.SerSys GlobalTheory.LocGL GlobalTheory.SmGL GlobalTheory.SplitWeil

theorem UpperTheory.One.M.mapsToProd_tw {g : ℕ} [Fact g.Prime] {n a b : ℕ} {V W W' W'' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']
    {π : Representation ℂ (GL (Fin n) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
    {ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W'} {ρ' : Representation ℂ (GL (Fin b) ℚ_[g]) W''} (μ : ℚ_[g]ˣ →* ℂˣ)
    (hμ : Supp.IsUnram μ) (e : W' ≃ₗ[ℂ] W'')
    (he : ∀ y v, ρ' y (e v) = ((μ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) • e (ρ y v)) (h : Supp.MapsToProd π σ ρ) :
    Supp.MapsToProd π σ ρ' := by sorry
