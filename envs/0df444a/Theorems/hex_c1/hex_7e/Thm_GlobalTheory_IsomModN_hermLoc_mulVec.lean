-- Prove2me | Theorems.hex_c1.hex_7e.Thm_GlobalTheory_IsomModN_hermLoc_mulVec
-- name    : GlobalTheory.IsomModN.hermLoc_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:16.122524+00:00
-- url     : https://prove2.me/theorems/c17e1bc0-3c82-5d56-91ab-dd6364a0b4b2
-- title:
--   Isom Mod N: herm Loc mul Vec
-- statement:
--   The Isom Mod N construction uses the herm Loc mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L165-L171

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (G : Matrix (Fin r) (Fin r) E)

theorem GlobalTheory.IsomModN.hermLoc_mulVec {G' : Matrix (Fin r) (Fin r) E} {γ : Matrix (Fin r) (Fin r) (LocAlg v)}
    (h : G'.map (locEmb v) = γᵀ * G.map (locEmb v) * γ.map (locConj v)) (x y : Fin r → LocAlg v) :
    hermLoc v G (γ *ᵥ x) (γ *ᵥ y) = hermLoc v G' x y := by sorry
