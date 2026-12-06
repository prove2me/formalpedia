-- Prove2me | Theorems.hex_b4.hex_6b.Thm_GlobalTheory_AtTypeClosed_atType_of_ok
-- name    : GlobalTheory.AtTypeClosed.atType_of_ok
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:55:58.39071+00:00
-- url     : https://prove2.me/theorems/b46bbcc6-1b7e-514d-a764-575093f857fb
-- title:
--   At Type Closed: at Type of ok
-- statement:
--   The At Type Closed construction uses the at Type of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L92-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L92-L109

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.AtTypeClosed.atType_of_ok (hX : X.Ok) (hPr : Pr.Ok) {R : Ranks} {Ch : Chars X Pr R.m} (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (σ₀ : X.K →+* ℂ)
    (P : rowSG Pr sel (mu0 X.F X.E X.K S₀)) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k)
      (S : SymData k (R.m - 2) R.k), AtType Ch sel (mu0 X.F X.E X.K S₀) (cstSym Ch _) σ₀ P ι S := by sorry
