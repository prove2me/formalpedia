-- Prove2me | Theorems.hex_d9.hex_cc.Thm_GlobalTheory_UPel_HT_unifCls_tower
-- name    : GlobalTheory.UPel.HT.unifCls_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:33.808486+00:00
-- url     : https://prove2.me/theorems/d9ccfb54-455c-511a-819f-7c110874eb80
-- title:
--   HT: unif Cls tower
-- statement:
--   The HT construction uses the unif Cls tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L75-L82

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {g : ℕ} {Q : Type} [CommGroup Q] {L : Type} [AddCommGroup L]
  (e : (Fin g → ℂ) → Q) (P : L →+ (Fin g → ℂ))

theorem GlobalTheory.UPel.HT.unifCls_tower (hadd : ∀ z w, e (z + w) = e z * e w) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : L) :
    e (((n * m : ℕ) : ℂ)⁻¹ • P v) ^ m = e ((n : ℂ)⁻¹ • P v) := by sorry
