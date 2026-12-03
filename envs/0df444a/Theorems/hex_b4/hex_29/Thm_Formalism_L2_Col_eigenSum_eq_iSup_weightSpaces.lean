-- Prove2me | Theorems.hex_b4.hex_29.Thm_Formalism_L2_Col_eigenSum_eq_iSup_weightSpaces
-- name    : Formalism.L2.Col.eigenSum_eq_iSup_weightSpaces
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:11.065544+00:00
-- url     : https://prove2.me/theorems/b429bde2-9c69-5682-9ca9-0f5a7a9486cb
-- title:
--   Col: eigen Sum eq i Sup weight Spaces
-- statement:
--   The Col construction uses the eigen Sum eq i Sup weight Spaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L300-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L300-L314

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
variable [IsLocalRing O]

theorem Formalism.L2.Col.eigenSum_eq_iSup_weightSpaces (hc : PairComm op)
    (hint : ∀ i μ, (op i).maxGenEigenspace μ ≠ ⊥ → μ ∈ (algebraMap O K).range)
    (hinj : Function.Injective (algebraMap O K)) (C : (I → K) → Prop) :
    eigSum op C = ⨆ (ψ : hAlg O op →ₐ[O] O) (_ : C (sysOf ψ)), W (hAlg O op) (pt ψ) := by sorry
