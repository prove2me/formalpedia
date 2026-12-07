-- Prove2me | Theorems.hex_d5.hex_a7.Thm_GlobalTheory_Mem_Col2_KerRat_sum_step
-- name    : GlobalTheory.Mem.Col2.KerRat.sum_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:28.769701+00:00
-- url     : https://prove2.me/theorems/d5a72e45-73c9-5dc4-bfa8-72cf54741704
-- title:
--   Ker Rat: sum step
-- statement:
--   The Ker Rat construction uses the sum step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L30-L47

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)

theorem GlobalTheory.Mem.Col2.KerRat.sum_step {E K M β : Type} [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] [AddCommGroup M] [Module K M]
    {n : ℕ} (S : GStep E K n) {i : Fintype S.Cl} [Fintype β] (e : β ≃ S.β) (T : β → GSD K) (hT : ∀ a, (T a).Ok)
    (π : ∀ a, S.D (e a) → (T a).D) (hs : ∀ a, Function.Surjective (π a))
    (h1 : ∀ a (g : S.G (e a)) d, ∃ g' : (T a).G, π a (g • d) = g' • π a d)
    (h2 : ∀ a (g' : (T a).G) d d', g' • π a d = π a d' → ∃ g : S.G (e a), g • d = d')
    (h3 : ∀ a d, Nat.card (MulAction.stabilizer (S.G (e a)) d) = Nat.card (MulAction.stabilizer (T a).G (π a d)))
    (F : S.Cl → M) (f : ∀ a, (T a).D → M) (hF : ∀ a q, F ⟨e a, q⟩ = f a (π a (S.rp _ q)))
    (hf : ∀ a (g : (T a).G) d, f a (g • d) = f a d) :
    ∑ c, ((Nat.card (S.Stab c) : ℕ) : K)⁻¹ • F c = ∑ a, (T a).csOf (hT a) (T a).outSec (f a) := by sorry
