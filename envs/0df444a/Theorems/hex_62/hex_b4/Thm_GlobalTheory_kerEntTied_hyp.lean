-- Prove2me | Theorems.hex_62.hex_b4.Thm_GlobalTheory_kerEntTied_hyp
-- name    : GlobalTheory.kerEntTied_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:20:12.983364+00:00
-- url     : https://prove2.me/theorems/62b48a4d-e149-5d28-a061-0fc4f2da3e2a
-- title:
--   Global Theory: ker Ent Tied hyp
-- statement:
--   The Global Theory construction uses the ker Ent Tied hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfHeckeCharacterConditions.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfHeckeCharacterConditions.lean#L24-L31

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_4b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodIdealFgAndSelfDual
import Definitions.hex_3b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodLatticeIdealFgOfHeckeCharactersStatement
import Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevelsStatement
import Definitions.hex_b8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfHeckeCharacterConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory

theorem GlobalTheory.kerEntTied_hyp : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ j, ∃ e, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ e j (t.glob.mu0 j)) → (∀ (j : Fin D.R.m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 t.X.E)), (∀ i, ((t.Pr.g i : ℕ) : 𝓞 t.X.E) ∉ v.asIdeal) → t.seam.σ₀ (t.Ch.muVal j v : t.X.K) = (((t.glob.mu0 j).val v : ℂˣ) : ℂ)) → (∀ μ k, D.host.g k ∉ Y.Qp μ) → t.TopPinned → t.Hyp := by sorry
