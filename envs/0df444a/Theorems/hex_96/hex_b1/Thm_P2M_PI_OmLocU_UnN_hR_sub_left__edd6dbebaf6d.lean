-- Prove2me | Theorems.hex_96.hex_b1.Thm_P2M_PI_OmLocU_UnN_hR_sub_left__edd6dbebaf6d
-- name    : P2M_PI_OmLocU_UnN_hR_sub_left__edd6dbebaf6d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:02.940409+00:00
-- url     : https://prove2.me/theorems/96b1e322-e3f6-5bd6-a27f-11963d014765
-- title:
--   P2 M PI Om Loc U Un N h R sub left  edd6dbebaf6d: P2 M PI Om Loc U Un N h R sub left  edd6dbebaf6d
-- statement:
--   The P2 M PI Om Loc U Un N h R sub left  edd6dbebaf6d construction uses the P2 M PI Om Loc U Un N h R sub left  edd6dbebaf6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L48-L50

import Mathlib
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_UnN_hR_sub_left__edd6dbebaf6d (x y z : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J (x - y) z = hR (Fv F v) σ J x z - hR (Fv F v) σ J y z := by sorry

alias «PI».«OmLocU».«UnN».«hR_sub_left'» := P2M_PI_OmLocU_UnN_hR_sub_left__edd6dbebaf6d
