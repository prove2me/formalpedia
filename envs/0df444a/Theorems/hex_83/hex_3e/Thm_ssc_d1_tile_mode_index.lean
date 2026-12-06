-- Prove2me | Theorems.hex_83.hex_3e.Thm_ssc_d1_tile_mode_index
-- name    : ssc_d1_tile_mode_index
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:30.994628+00:00
-- url     : https://prove2.me/theorems/833e10f6-2adb-5714-b89a-99c077eb857c
-- title:
--   Indexing all packed tile modes by their endpoints
-- statement:
--   The numerical tile-and-exponent index of each mode determines its destination and source. A sum over all numerical indices supported on a single destination is exactly the sum over that destination's incoming modes.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, modes for interactions between groups. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_20.hex_d6.Def_SscTileModes

theorem ssc_d1_tile_mode_index {Z R : Type} [Fintype Z] [AddCommMonoid R] {r : ℕ} (ends : Z → Fin r × Fin r) :
    let address := Ssc.D1.modeAddress ends
    (∀ (g : Fin r) (v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) g), ends (address ⟨g,v⟩)=(g,v.1)) ∧
    ∀ (g : Fin r) (f : Z → R), (∀ z, (ends z).1≠g → f z=0) →
      ∑ z, f z = ∑ v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) g, f (address ⟨g,v⟩) := by sorry
