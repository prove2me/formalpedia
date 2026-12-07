-- Prove2me | Theorems.hex_c6.hex_aa.Thm_exists_isoW_k
-- name    : exists_isoW_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:43.310743+00:00
-- url     : https://prove2.me/theorems/c6aa2774-a9db-5218-af5b-ddd4089b6ad8
-- title:
--   exists iso W k: exists iso W k
-- statement:
--   The exists iso W k construction uses the exists iso W k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsIsotropicSplittingAtInertPrime.lean#L45-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsIsotropicSplittingAtInertPrime.lean#L45-L91

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_92.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsIsotropicSplittingAtInertPrime
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
open PositivityTheory.ThKH.Iwas GlobalTheory.LFun GlobalTheory.LFun.InertChart Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
  {w : HeightOneSpectrum (𝓞 E)}

theorem exists_isoW_k {σ : E →ₐ[F] E} {B : Base F E} {n d : ℕ} {W : Spc F E d} {r s : ℕ} (hB : _root_.UpperTheory.TP.W.GoodK σ B)
    (hW : W.IsSkew σ B r s) (h2 : 2 * n ≤ d) (hw : IsInertAt F E v w) : ∃ Y R, IsIsoW σ W v (n := n) Y R := by sorry
