-- Prove2me | Theorems.hex_c6.hex_b6.Thm_GlobalTheory_PeriodOnStep_period_embF
-- name    : GlobalTheory.PeriodOnStep.period_embF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:44:51.054418+00:00
-- url     : https://prove2.me/theorems/c6b68108-901a-5aad-bb39-968287c7e1e4
-- title:
--   Period On Step: period emb F
-- statement:
--   The Period On Step construction uses the period emb F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingOfIsFormsOf.lean#L242-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingOfIsFormsOf.lean#L242-L251

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum GlobalTheory.Mem.Col2
open scoped Matrix ComplexOrder

theorem GlobalTheory.PeriodOnStep.period_embF {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι]
    {R : Ranks} {I : ChainIn E K ι R} (Q : PerIn I) (emb : ι → E →+* K) (σ : K →+* ℂ) (hI : I.Ok) (hQ : Q.Ok)
    (hc : ι → HCParam R) (hF : (Q.S'.fam emb Q.sgT).Ok) (x : Q.S'.FormsK emb Q.sgT hF) (F : Q.Mt emb σ)
    (y : Q.S'.Cl → VV K Q.sgT) (hy : ∀ c, Q.rd emb σ F c = MvPolynomial.map σ (y c).1) :
    (Q.per emb σ hI hQ hc).period (Q.S'.embF emb σ Q.sgT hF x) F = letI := Q.clFin hQ
      σ (∑ c : Q.S'.Cl, ((Nat.card (Q.S'.Stab c) : ℕ) : K)⁻¹ * pairBK Q.sgT (x.1 c) (y c)) := by sorry
