-- Prove2me | Theorems.hex_c4.hex_51.Thm_GlobalTheory_PhiOneVal_mem_prime_iff_pr_inv_notMem
-- name    : GlobalTheory.PhiOneVal.mem_prime_iff_pr_inv_notMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:35:17.466324+00:00
-- url     : https://prove2.me/theorems/c451b87f-3b8e-5e40-be2f-6765e67e6d2c
-- title:
--   Phi One Val: mem prime iff pr inv not Mem
-- statement:
--   The Phi One Val construction uses the mem prime iff pr inv not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsDenomNotMemOfPrInt.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsDenomNotMemOfPrInt.lean#L14-L19

import Mathlib
import Definitions.hex_37.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCond
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDenomNotMemOfPrInt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PhiOneVal
noncomputable section
open GlobalTheory GlobalTheory.PhiOneVal

theorem GlobalTheory.PhiOneVal.mem_prime_iff_pr_inv_notMem {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (p : SplitPt D k) (P : HeightOneSpectrum (𝓞 D.host.E))
    (h : Formalism.L2.NTheta.IsIdemAt p.e P) (x : 𝓞 D.host.E) (hx : x ≠ 0) :
    x ∈ P.asIdeal ↔ p.pr (incA D ((x : D.host.E)⁻¹)) ∉ 𝒪[k] := by sorry
