-- Prove2me | Theorems.hex_57.hex_6b.Thm_UpperTheory_V_Ws_Chain_seedRes
-- name    : UpperTheory.V.Ws.Chain.seedRes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:45:58.883745+00:00
-- url     : https://prove2.me/theorems/576b7c48-5e43-50fb-a2cd-4b0290ce7bc1
-- title:
--   Chain: seed Res
-- statement:
--   The Chain construction uses the seed Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/SeedRes.lean#L47-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/SeedRes.lean#L47-L76

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_SeedRes
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Chain.seedRes :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D) (ι : PadicAlgCl l ≃+* ℂ) (𝔞 : Amb l) {c₁ : Coef l} (h : c.O ≤ c₁.O) (Q : PD T.ι (G T.F Ω) c₁.O),
      T.SeedPair ι h Q → (T.fr ∅).IsRes (𝔞.red c) (Q.map (𝔞.red c₁)) ∧
        (Fr.InV (Φ := T.fr ∅) (Q.map (residue c₁.O)) → Fr.InV (Φ := T.fr ∅) (Q.map (𝔞.red c₁))) ∧
        ∀ w, Ent (Q.map (residue c₁.O)).r w → Ent (Q.map (𝔞.red c₁)).r w := by sorry
