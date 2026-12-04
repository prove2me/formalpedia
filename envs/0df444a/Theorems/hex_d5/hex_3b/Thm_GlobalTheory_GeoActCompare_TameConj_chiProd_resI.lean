-- Prove2me | Theorems.hex_d5.hex_3b.Thm_GlobalTheory_GeoActCompare_TameConj_chiProd_resI
-- name    : GlobalTheory.GeoActCompare.TameConj.chiProd_resI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:00:33.800245+00:00
-- url     : https://prove2.me/theorems/d53b2071-37f1-5c09-93a5-4653e4a0c8cc
-- title:
--   Tame Conj: chi Prod res I
-- statement:
--   The Tame Conj construction uses the chi Prod res I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameCharacterFromProduct.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameCharacterFromProduct.lean#L162-L173

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA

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
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameConj.chiProd_resI {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) {Pg : Finset (Formalism.L2.DIV.Pl E)} (hle : ∀ w : ↥Pg, I ≤ w.1.asIdeal)
    {K : Type} [Field K] (σ : K →+* ℂ) (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ)
    (u ub : (Formalism.L2.Herm.intAf F E)ˣ) :
    ∏ w : ↥Pg, (σ ((χ w (Units.map (Formalism.L2.DIV.resS F w.1).toMonoidHom u) : Kˣ) : K))⁻¹ *
        σ ((χ w (Units.map (Formalism.L2.DIV.resS F w.1).toMonoidHom ub) : Kˣ) : K) =
      (σ ((chiProd hle χ (Units.map (resI F I hI).toMonoidHom u) : Kˣ) : K))⁻¹ *
        σ ((chiProd hle χ (Units.map (resI F I hI).toMonoidHom ub) : Kˣ) : K) := by sorry
