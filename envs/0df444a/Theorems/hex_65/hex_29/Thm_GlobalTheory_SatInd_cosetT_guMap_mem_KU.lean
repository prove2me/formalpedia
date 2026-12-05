-- Prove2me | Theorems.hex_65.hex_29.Thm_GlobalTheory_SatInd_cosetT_guMap_mem_KU
-- name    : GlobalTheory.SatInd.cosetT_guMap_mem_KU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:49:43.55009+00:00
-- url     : https://prove2.me/theorems/65292871-8de0-5ef7-80d3-80636daad6fa
-- title:
--   Sat Ind: coset T gu Map mem KU
-- statement:
--   The Sat Ind construction uses the coset T gu Map mem KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryTorusUnipotentCosetTransportIff.lean#L138-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryTorusUnipotentCosetTransportIff.lean#L138-L154

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_66.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
open GlobalTheory GlobalTheory.SatInd
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
local notation "⟪" b "⟫" => (((b : GU _ _) : GL (Fin _) K) : Matrix (Fin _) (Fin _) K)

theorem GlobalTheory.SatInd.cosetT_guMap_mem_KU (g : K ≃+* K) {σ σ' : K →+* K} (hg : ∀ x, g (σ x) = σ' (g x))
    (hint : ∀ x, x ∈ intL K ↔ g x ∈ intL K) {n : ℕ} {k : GU σ n} (hk : k ∈ KU σ n) :
    guMap g hg n k ∈ KU σ' n := by sorry
