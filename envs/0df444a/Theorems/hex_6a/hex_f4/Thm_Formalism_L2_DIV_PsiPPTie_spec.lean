-- Prove2me | Theorems.hex_6a.hex_f4.Thm_Formalism_L2_DIV_PsiPPTie_spec
-- name    : Formalism.L2.DIV.PsiPPTie.spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:28.900331+00:00
-- url     : https://prove2.me/theorems/6af42d07-64a6-5bcf-a4db-7ce22b0f6daa
-- title:
--   Psi PPTie: spec
-- statement:
--   The Psi PPTie construction uses the spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L215-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L215-L226

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7) {G : Type} [Group G]
variable {D}

theorem Formalism.L2.DIV.PsiPPTie.spec {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ}
    {eG : G ≃* Formalism.BasicNotions.G0g D.nd} (h : PsiPPTie D P0 ψ0 Ps ψs eG) :
    ∃ (Pg : Finset (Pl D.host.E)) (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
      (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1))
      (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL) (eC : G ≃* G0 Pg D.R.r),
      LvlTie D P0 ψ0 Ps ψs eG Pg pl res ψ eC ∧ Pg = pgOf D ∧
      (∀ kv, ((pl kv : Pl D.host.E)) = D.naut.plGw kv.1 kv.2) ∧
      (∀ kv (c : kP (pl kv).1), D.what₂.embLL (ψ (pl kv).1 c) = psiTxt D (res kv) c) ∧
      ∀ g kv, eC g (pl kv) = Matrix.GeneralLinearGroup.map (res kv).symm.toRingHom (eG g kv) := by sorry
