-- Prove2me | Theorems.hex_6b.hex_46.Thm_Formalism_MainNotions_G_Inhab_one_mem_Hten
-- name    : Formalism.MainNotions.G.Inhab.one_mem_Hten
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:39:15.014297+00:00
-- url     : https://prove2.me/theorems/6b462f29-f5ff-5cd9-8490-b46278999286
-- title:
--   Inhab: one mem Hten
-- statement:
--   The Inhab construction uses the one mem Hten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLP.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLP.lean#L17-L21

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.MainNotions.G.Inhab.one_mem_Hten (Λ : Fin n' → Submodule O (Fin (0 + 1) → Kf)) : (1 : MvPolynomial _ Kf) ∈ Hten O (Z0 n') Λ := by sorry
