-- Prove2me | Theorems.hex_c6.hex_6a.Thm_GlobalTheory_AdelicDetSpan_comp_mulVec
-- name    : GlobalTheory.AdelicDetSpan.comp_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:27:24.358992+00:00
-- url     : https://prove2.me/theorems/c66aeb32-603b-57a0-aa0e-1d2c1504b047
-- title:
--   Adelic Det Span: comp mul Vec
-- statement:
--   The Adelic Det Span construction uses the comp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L113-L117

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdelicDetSpan
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AdelicDetSpan.comp_mulVec {n : ℕ} (h : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E))
    (X : Matrix (Fin n) (Fin n) E) (P : HeightOneSpectrum (𝓞 E)) (i j : Fin n) :
    comp P (h.mulVec (fun k => algebraMap E (FiniteAdeleRing (𝓞 E) E) (X k j)) i) =
      ((comp P).mapMatrix h * (algebraMap E (P.adicCompletion E)).mapMatrix X) i j := by sorry
