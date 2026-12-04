-- Prove2me | Theorems.hex_88.hex_90.Thm_GlobalTheory_FunObj_eq_one_of_conj_mem
-- name    : GlobalTheory.FunObj.eq_one_of_conj_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:56:01.233007+00:00
-- url     : https://prove2.me/theorems/889084b6-c369-5864-ad88-08d96bc00bcb
-- title:
--   Fun Obj: eq one of conj mem
-- statement:
--   The Fun Obj construction uses the eq one of conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfConjMemOfPow.lean#L142-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfConjMemOfPow.lean#L142-L166

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)} {𝔪 : Ideal (𝓞 E)}

theorem GlobalTheory.FunObj.eq_one_of_conj_mem (hH : IsHerm (hc.sig : E →+* E) J) (hd : IsUnit J.det) (hdef : IsTotDef hc.sig J)
    (hΛ : Submodule.IsLattice E Λ) (h𝔪 : 𝔪 ≠ ⊥) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (w w' : HeightOneSpectrum (𝓞 E)) (hw : 𝔪 ≤ w.asIdeal) (hw' : 𝔪 ≤ w'.asIdeal) (hpw : (p : 𝓞 E) ∈ w.asIdeal)
    (hqw : (q : 𝓞 E) ∈ w'.asIdeal) {g : GL (Fin n) 𝒜} {γ : GL (Fin n) E} (hγ : γ ∈ UR hc J)
    (h : g⁻¹ * bc ιA γ * g ∈ congLev hc J Λ 𝔪) : γ = 1 := by sorry
