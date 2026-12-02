-- Prove2me | Theorems.hex_a7.hex_d8.Thm_GroundTheory_ProfCoh_LeibnizPairing_piHomologyIso_hom_pi_homology
-- name    : GroundTheory.ProfCoh.LeibnizPairing.piHomologyIso_hom_pi_homology
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:51.756423+00:00
-- url     : https://prove2.me/theorems/a7d83b97-8aa1-5c09-9dab-4f23d4f271a1
-- title:
--   Leibniz Pairing: pi Homology Iso hom pi homology
-- statement:
--   The Leibniz Pairing construction uses the pi Homology Iso hom pi homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CupLeibniz.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CupLeibniz.lean#L91-L104

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
open GroundTheory.ProfCoh.LeibnizPairing
variable {k : Type u} [CommRing k] {ι : Type u} {K N P : ι → CochainComplex (ModuleCat.{u} k) ℕ}
  (μs : ∀ v, LeibnizPairing (K v) (N v) (P v))

theorem GroundTheory.ProfCoh.LeibnizPairing.piHomologyIso_hom_pi_homology {r s n : ℕ} (h : r + s = n)
    (x : (piComplex K).homology r) (y : (piComplex N).homology s) (v : ι) :
    (piHomologyIso P n).hom.hom ((pi μs).homology h x y) v =
      (μs v).homology h ((piHomologyIso K r).hom.hom x v) ((piHomologyIso N s).hom.hom y v) := by sorry
