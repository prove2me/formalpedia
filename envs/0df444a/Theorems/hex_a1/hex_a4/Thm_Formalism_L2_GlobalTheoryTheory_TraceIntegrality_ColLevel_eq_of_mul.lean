-- Prove2me | Theorems.hex_a1.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ColLevel_eq_of_mul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.eq_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:26.788691+00:00
-- url     : https://prove2.me/theorems/a1a4b452-549e-525b-80e9-081094fb921b
-- title:
--   Col Level: eq of mul
-- statement:
--   The Col Level construction uses the eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieSep.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieSep.lean#L26-L37

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.eq_of_mul {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
    {c c' : C.cls 0} (a k : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    (ha : a ∈ (ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)).subgroupOf
      (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)))
    (hk : (k : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ L.U)
    (h : L.y c' = a * L.y c * k) : c = c' := by sorry
