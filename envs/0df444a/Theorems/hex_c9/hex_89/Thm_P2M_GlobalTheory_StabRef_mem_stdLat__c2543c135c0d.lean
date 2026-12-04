-- Prove2me | Theorems.hex_c9.hex_89.Thm_P2M_GlobalTheory_StabRef_mem_stdLat__c2543c135c0d
-- name    : P2M_GlobalTheory_StabRef_mem_stdLat__c2543c135c0d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:52.054404+00:00
-- url     : https://prove2.me/theorems/c98926ec-58d3-5bca-9153-1f4d660cbf89
-- title:
--   P2 M Global Theory Stab Ref mem std Lat  c2543c135c0d: P2 M Global Theory Stab Ref mem std Lat  c2543c135c0d
-- statement:
--   The P2 M Global Theory Stab Ref mem std Lat  c2543c135c0d construction uses the P2 M Global Theory Stab Ref mem std Lat  c2543c135c0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemStabLIff.lean#L27-L28

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.StabRef
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_GlobalTheory_StabRef_mem_stdLat__c2543c135c0d {n : ℕ} (x : Sp E n) : x ∈ stdLat E n ↔ ∀ i, ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = x i := by sorry

alias «GlobalTheory».«StabRef».«mem_stdLat'» := P2M_GlobalTheory_StabRef_mem_stdLat__c2543c135c0d
