-- Prove2me | Theorems.hex_7b.hex_4b.Thm_GlobalTheory_T_restricted_archimedean_gl_exists
-- name    : GlobalTheory.T.restricted_archimedean_gl_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:52:59.787391+00:00
-- url     : https://prove2.me/theorems/7b4b699d-f44b-507c-a108-541b7c8a085e
-- title:
--   T: restricted archimedean gl exists
-- statement:
--   The T construction uses the restricted archimedean gl exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExistsStatement.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExistsStatement.lean#L16-L27

import Mathlib
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_08.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExistsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restricted_archimedean_gl_exists : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∀ w : InfinitePlace F, ∃ g : GL (Fin (dim σ J X Y)) (w.Completion ⊗[F] E),
      (∃ ε : Fin (dim σ J X Y) → Bool, Formalism.UG.cT (sigR _ σ) g.1 * JR w.Completion (J0 σ J X Y) * g.1 =
        Matrix.diagonal fun i => if ε i then 1 else -1) ∧
      (∃ c : Fin r → w.Completion ⊗[F] E, Formalism.UG.cT (sigR _ σ) (g⁻¹).1 * (g⁻¹).1 * (X0 σ J X Y).map (inclR (F := F) w.Completion) =
        (JR w.Completion (J0 σ J X Y) * (Y0 σ J X Y).map (inclR (F := F) w.Completion) : Matrix _ _ (w.Completion ⊗[F] E)) * Matrix.diagonal c) ∧
      Formalism.UG.cT (sigR _ σ) (g⁻¹).1 * (g⁻¹).1 = Formalism.UG.cT (sigR _ σ) ((P σ J X Y).map (inclR (F := F) w.Completion)) *
        (Formalism.UG.cT (sigR _ σ) (Formalism.UG.bc (compInf F E w) a⁻¹).1 * (Formalism.UG.bc (compInf F E w) a⁻¹).1) * (P σ J X Y).map (inclR (F := F) w.Completion) := by sorry
