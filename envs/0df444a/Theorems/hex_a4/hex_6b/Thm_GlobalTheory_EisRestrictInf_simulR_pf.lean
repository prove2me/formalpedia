-- Prove2me | Theorems.hex_a4.hex_6b.Thm_GlobalTheory_EisRestrictInf_simulR_pf
-- name    : GlobalTheory.EisRestrictInf.simulR_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:30.047559+00:00
-- url     : https://prove2.me/theorems/a46bf459-7b44-57a4-9c05-0f6492754f48
-- title:
--   Eis Restrict Inf: simul R pf
-- statement:
--   The Eis Restrict Inf construction uses the simul R pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L229-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L229-L260

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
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
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictInf
open Formalism.UG (cT)

theorem GlobalTheory.EisRestrictInf.simulR_pf : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (w : InfinitePlace F) (n m : ℕ) (C : Matrix (Fin n) (Fin m) (w.Completion ⊗[F] E))
    (L : Matrix (Fin m) (Fin n) (w.Completion ⊗[F] E)) (J0 θ0 : Matrix (Fin m) (Fin m) (w.Completion ⊗[F] E)),
    IsCMExt F E σ → L * C = 1 → Formalism.UG.cT (sigR _ σ) J0 = J0 → θ0 * θ0 = 1 → Formalism.UG.cT (sigR _ σ) C * C = J0 * θ0 →
    ∃ g : GL (Fin m) (w.Completion ⊗[F] E), (∃ ε : Fin m → Bool, Formalism.UG.cT (sigR _ σ) g.1 * J0 * g.1 =
      Matrix.diagonal fun i => if ε i then 1 else -1) ∧ Formalism.UG.cT (sigR _ σ) (g⁻¹).1 * (g⁻¹).1 = Formalism.UG.cT (sigR _ σ) C * C := by sorry
