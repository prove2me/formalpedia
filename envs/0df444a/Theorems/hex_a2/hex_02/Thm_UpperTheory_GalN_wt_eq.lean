-- Prove2me | Theorems.hex_a2.hex_02.Thm_UpperTheory_GalN_wt_eq
-- name    : UpperTheory.GalN.wt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:56:21.28422+00:00
-- url     : https://prove2.me/theorems/a202adab-c51d-5650-95b9-fd48cfb544af
-- title:
--   Gal N: wt eq
-- statement:
--   The Gal N construction uses the wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L71-L78

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]

theorem UpperTheory.GalN.wt_eq {l' : ℕ} [Fact l'.Prime] (ha : 1 ≤ a) {π : CuspSub E a} {χ χ' : HChar (maximalRealSubfield E)}
    {ι : Qbar l ≃+* ℂ} {ι' : Qbar l' ≃+* ℂ} {r : G E Ω →* GL (Fin a) (Qbar l)} {r' : G E Ω →* GL (Fin a) (Qbar l')}
    {wt wt' : ℤ} {HT : (E →+* Qbar l) → Multiset ℤ} {HT' : (E →+* Qbar l') → Multiset ℤ}
    (H : IsGalU π χ ι r wt HT) (H' : IsGalU π χ' ι' r' wt' HT') : wt = wt' := by sorry
