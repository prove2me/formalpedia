-- Prove2me | Theorems.hex_7d.hex_0b.Thm_Formalism_L2_SG_PackageTie_normSq_K0_eq_hilbertSchmidt
-- name    : Formalism.L2.SG.PackageTie.normSq_K0_eq_hilbertSchmidt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:59.268126+00:00
-- url     : https://prove2.me/theorems/7d0b2376-6b63-5fe0-a704-a93ecb2d2760
-- title:
--   Package Tie: norm Sq K0 eq hilbert Schmidt
-- statement:
--   The Package Tie construction uses the norm Sq K0 eq hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PackageTie.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PackageTie.lean#L208-L214

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
  {s : SData R F E sig Word Tau hc} {u u' : Word}
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁} {e : τ ≃ s.Term u u'} {J : (s.Cu u' →L[ℂ] s.Cu u) →ₗ[ℂ] H}

theorem Formalism.L2.SG.PackageTie.normSq_K0_eq_hilbertSchmidt (hT : TieAt s u u' X e J) (hexp : KExpansion s u u') (habs : KAbsConv s u u')
    (hid : ∀ t : s.Term u u', s.isId t → s.Gterm t = 0) (hK2 : Kpp s u u' = 0) :
    ‖X.K0‖ ^ 2 = hsNormSq (Kmat s u u') := by sorry
