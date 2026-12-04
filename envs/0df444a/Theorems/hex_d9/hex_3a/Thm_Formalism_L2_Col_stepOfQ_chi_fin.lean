-- Prove2me | Theorems.hex_d9.hex_3a.Thm_Formalism_L2_Col_stepOfQ_chi_fin
-- name    : Formalism.L2.Col.stepOfQ_chi_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:16.214+00:00
-- url     : https://prove2.me/theorems/d93ab246-f8b3-50a6-8287-9c23c80e454b
-- title:
--   Col: step Of Q chi fin
-- statement:
--   The Col construction uses the step Of Q chi fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLev.lean#L246-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLev.lean#L246-L266

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn underPl)
open Formalism.UG
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {Θ : LevQFam E K n Q}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
variable (q : QLoc hc n Q Θ) (H : Subgroup (GLG E n SG))
variable {π : 𝓞 E} {T f : ℕ} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
variable (q : QLoc hc n Q Θ)
variable (hc n)

theorem Formalism.L2.Col.stepOfQ_chi_fin (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ)
    (hQ : QOpen q) (hQT : ∀ P : Q, (T : 𝓞 F) ∉ (qv F P.1).asIdeal) (σ₀ : K →+* ℂ)
    (hlam : ∃ m : ℕ, 0 < m ∧ ∀ h, lam h ^ m = 1) (hchr : ∀ P : Q, ∃ m : ℕ, 0 < m ∧ ∀ k, q.chr P k ^ m = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ κ, (stepOfQ hc n Hw q hB hTπ hST hcard hSG hidx lam hQ hQT σ₀).chi κ ^ m = 1 := by sorry
